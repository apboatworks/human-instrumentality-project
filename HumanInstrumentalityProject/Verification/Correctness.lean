import HumanInstrumentalityProject.Verification.Connectivity

namespace HIP
variable {H : Type} {p : Plan H} {s t : State H} {c : Scenario}

theorem sustained (a : H) (hr : p.renew a = true) (n : Nat) :
    fuel p a n = p.stock a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fuel, hr, ih]
    exact Nat.succ_sub_one _

theorem depletion (a : H) (hr : p.renew a = false) (n : Nat) :
    fuel p a n = p.stock a - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fuel, hr, ih]
    exact (Nat.sub_succ _ _).symm

theorem finite_stock_is_mortal (a : H) (hr : s.plan.renew a = false) :
    Mortal s a :=
  ⟨s.plan.stock a, (depletion a hr _).trans (Nat.sub_self _)⟩

theorem deathless_iff (u : State H) :
    Deathless u ↔ ∀ a, 0 < u.plan.stock a ∧ u.plan.renew a = true := by
  constructor
  · intro live a
    refine ⟨live a 0, ?_⟩
    cases hr : u.plan.renew a with
    | true => rfl
    | false =>
      obtain ⟨n, hn⟩ := finite_stock_is_mortal (s := u) a hr
      exact False.elim (Nat.ne_of_gt (live a n) hn)
  · intro supply a n
    unfold Alive
    rw [sustained a (supply a).2 n]
    exact (supply a).1

/-- The contract is evaluated independently of the transition rules.
The last conjunct is a characterization, not a promise of immortality. -/
def Assessment (c : Scenario) (s t : State H) :=
  TreeOfLife c ∧ Preserved s t ∧ SingleForm t ∧ Dissolved t ∧ Fluid t ∧
    (¬ PersonalSurvival t) ∧ (Deathless t ↔ ∀ a, t.plan.renew a = true)

theorem assess_run (run : Run c p s t) (r : Routing p) (supply : ∀ a, 0 < p.stock a) :
    Assessment c s t := by
  obtain ⟨hc, hs, rfl⟩ := run_iff.mp run
  have one : SingleForm (outcome s p) := (outcome_criterion hs).mpr ⟨supply, r.connected⟩
  obtain ⟨down, sea⟩ := single_requires_dissolution hs.1 one
  refine ⟨ready_yields_tree hc, ⟨rfl, rfl⟩, one, down, sea,
    single_excludes_personal_survival hs.1 one, ?_⟩
  apply (deathless_iff _).trans
  exact ⟨fun h a => (h a).2, fun h a => ⟨supply a, h a⟩⟩

/-- Feasibility and correctness for every assessed execution with these inputs. -/
theorem human_instrumentality_project_verified
    (hc : Ready c) (hs : Initial s) (r : Routing p) (supply : ∀ a, 0 < p.stock a) :
    (∃ u, Run c p s u) ∧ ∀ u, Run c p s u → Assessment c s u :=
  ⟨⟨outcome s p, run_iff.mpr ⟨hc, hs, rfl⟩⟩, fun _ h => assess_run h r supply⟩

/-- Reconstitution is optional and external to the forward protocol.
For an included viable origin it restores separate living embodiment
and the original labels, even if the collective access policy persists. -/
theorem individual_existence_can_be_restored (run : Run c p s t)
    (one : SingleForm t) (choose : H → Bool) (a : H) (yes : choose a = true) :
    Individual (restore t choose) a ∧ Alive (restore t choose) a 0 ∧
      (restore t choose).soul a = s.soul a ∧ (restore t choose).memory a = s.memory a ∧
      ¬ SingleForm (restore t choose) := by
  obtain ⟨_, hs, rfl⟩ := run_iff.mp run
  have ind : Individual (restore (outcome s p) choose) a :=
    at_field_preserves_individuality
      (by unfold restore; dsimp only; rw [yes]; rfl)
      (by unfold restore; dsimp only; rw [yes]; rfl)
  refine ⟨ind, one.2.1 a, rfl, rfl, fun h => ?_⟩
  obtain ⟨b, d⟩ := hs.1.2 a
  exact ind.2 b d (h.2.2 a b)

end HIP

import HumanInstrumentalityProject.Instrumentality.Mechanism

namespace HIP
variable {H : Type} {R S : H → H → Prop} {x y z : H} {s : State H}

theorem Path.append (h : Path R x y) (k : Path R y z) : Path R x z := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem Path.reverse (sym : ∀ a b, R a b → R b a) (h : Path R x y) :
    Path R y x := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact ih.append (.cons (sym _ _ e) (.nil _))

theorem Path.map (f : ∀ a b, R a b → S a b) (h : Path R x y) : Path S x y := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (f _ _ e) ih

theorem bond_equivalence (t : State H) : Equivalence (Path (Bond t)) :=
  ⟨Path.nil, fun h => h.reverse (fun _ _ e => ⟨e.2.1, e.1, e.2.2.symm⟩),
    fun h k => h.append k⟩

theorem path_requires_open (d : x ≠ y) (h : Path (Bond s) x y) : OpenAt s x := by
  cases h with
  | nil => exact False.elim (d rfl)
  | cons e _ => exact e.1

theorem field_isolates (hf : s.field x = true) (d : x ≠ y) : Separated s x y :=
  fun path => Bool.noConfusion (hf.symm.trans (path_requires_open d path).1)

theorem at_field_preserves_individuality (hf : s.field x = true)
    (hb : s.form x = .body) : Individual s x :=
  ⟨hb, fun _ => field_isolates hf⟩

/-- Body status alone also suffices under the fluid-only bond rule. -/
theorem individual_iff_body : Individual s x ↔ s.form x = .body := by
  refine ⟨fun h => h.1, fun hb => ⟨hb, fun _ d path => ?_⟩⟩
  cases hb.symm.trans (path_requires_open d path).2

theorem sea_before_assembly (hs : Initial s) :
    Dissolved (gaf (antiAT s)) ∧ Fluid (gaf (antiAT s)) ∧ ¬ SingleForm (gaf (antiAT s)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun one => ?_⟩
  obtain ⟨a⟩ := hs.1.1
  obtain ⟨b, d⟩ := hs.1.2 a
  have path := one.2.2 a b
  cases path with
  | nil => exact d rfl
  | cons e _ => exact Or.elim e.2.2 id id

theorem initial_is_colony (h : Initial s) (a : H) : Individual s a :=
  at_field_preserves_individuality (h.2 a).1 (h.2 a).2.1

theorem single_requires_dissolution (many : Plural H) (h : SingleForm s) :
    Dissolved s ∧ Fluid s := by
  have op (a : H) : OpenAt s a := by
    obtain ⟨b, d⟩ := many.2 a
    exact path_requires_open d (h.2.2 a b)
  exact ⟨fun a => (op a).1, fun a => (op a).2⟩

theorem single_excludes_personal_survival (many : Plural H) (h : SingleForm s) :
    ¬ PersonalSurvival s := by
  intro surv
  obtain ⟨a⟩ := many.1
  obtain ⟨b, d⟩ := many.2 a
  exact (surv a).1.2 b d (h.2.2 a b)

def Wire (p : Plan H) (a b : H) := p.seam a b ∨ p.seam b a

/-- Local obligations only. Orient one incident seam towards a smaller
natural number at every site other than the designated root. -/
structure Routing (p : Plan H) where
  root : H
  rank : H → Nat
  descend : ∀ a, a = root ∨ ∃ b, Wire p a b ∧ rank b < rank a

variable {p : Plan H}

theorem Routing.to_root (r : Routing p) (a : H) : Path (Wire p) a r.root := by
  generalize ha : r.rank a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    rcases r.descend a with h | ⟨b, edge, smaller⟩
    · rw [h]
      exact .nil _
    · exact .cons edge (ih (r.rank b) (ha ▸ smaller) b rfl)

theorem Routing.connected (r : Routing p) (a b : H) : Path (Wire p) a b :=
  (r.to_root a).append ((r.to_root b).reverse fun _ _ e => Or.symm e)

/-- Exact endpoint criterion for arbitrary plans, including unsuccessful ones. -/
theorem outcome_criterion (hs : Initial s) :
    SingleForm (outcome s p) ↔ (∀ a, 0 < p.stock a) ∧ ∀ a b, Path (Wire p) a b := by
  constructor
  · intro h
    exact ⟨h.2.1, fun a b => (h.2.2 a b).map fun _ _ e => e.2.2⟩
  · rintro ⟨life, links⟩
    exact ⟨hs.1.1, life, fun a b =>
      (links a b).map fun _ _ e => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, e⟩⟩

end HIP

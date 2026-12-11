import HumanInstrumentalityProject.Verification.Correctness

namespace HIP.Examples

inductive Site where
  | left | center | right
open Site

def index : Site → Nat
  | left => 0
  | center => 1
  | right => 2

/-- The end sites have no direct seam. -/
def chain (renew : Bool) : Plan Site where
  seam a b := index b = index a + 1
  stock a := index a + 1
  renew _ := renew
  access _ _ := True
  lonely a := a = left
  alienated a := a = right

def routing (b : Bool) : Routing (chain b) where
  root := left
  rank := index
  descend a := by
    cases a with
    | left => exact .inl rfl
    | center => exact .inr ⟨left, .inr rfl, by decide⟩
    | right => exact .inr ⟨center, .inr rfl, by decide⟩

def colony (b : Bool) : State Site where
  soul a := ⟨index a⟩
  memory a := 10 + index a
  field _ := true
  form _ := .body
  plan := { chain b with
    seam := fun _ _ => False
    access := fun a y => y = a
    lonely := fun _ => False
    alienated := fun _ => False }

theorem colony_initial (b : Bool) : Initial (colony b) := by
  refine ⟨⟨⟨left⟩, ?_⟩, fun a => ⟨rfl, rfl, Nat.succ_pos _, fun _ => Iff.rfl⟩⟩
  intro a
  cases a with
  | left => exact ⟨right, by intro h; cases h⟩
  | center => exact ⟨left, by intro h; cases h⟩
  | right => exact ⟨left, by intro h; cases h⟩

def result (b : Bool) := outcome (colony false) (chain b)

theorem chain_run (b : Bool) : Run readyScenario (chain b) (colony false) (result b) :=
  run_iff.mpr ⟨scenario_ready, colony_initial false, rfl⟩

theorem chain_assessed (b : Bool) : Assessment readyScenario (colony false) (result b) :=
  (human_instrumentality_project_verified scenario_ready (colony_initial false)
    (routing b) (fun _ => Nat.succ_pos _)).2 _ (chain_run b)

theorem chain_single (b : Bool) : SingleForm (result b) :=
  (chain_assessed b).2.2.1

/-- The same initial state and identical present stocks support opposite futures. -/
theorem divergent_futures :
    SingleForm (result false) ∧ SingleForm (result true) ∧
    (∀ a, fuel (result false).plan a 0 = fuel (result true).plan a 0) ∧
    (∀ a, Mortal (result false) a) ∧ ¬ Deathless (result false) ∧ Deathless (result true) := by
  refine ⟨chain_single false, chain_single true, fun _ => rfl,
    fun a => finite_stock_is_mortal a rfl, fun h => ?_, (deathless_iff _).mpr
      (fun _ => ⟨Nat.succ_pos _, rfl⟩)⟩
  exact Bool.noConfusion (((deathless_iff _).mp h left).2)

theorem deathless_without_dissolution :
    PersonalSurvival (colony true) ∧ Deathless (colony true) ∧ ¬ Dissolved (colony true) := by
  have live : Deathless (colony true) :=
    (deathless_iff _).mpr fun _ => ⟨Nat.succ_pos _, rfl⟩
  exact ⟨fun a => ⟨initial_is_colony (colony_initial true) a, live a⟩,
    live, fun h => Bool.noConfusion (h left)⟩

def islands : Plan Site := { chain true with seam := fun _ _ => False }

theorem dissolution_insufficient :
    ∃ t, Run readyScenario islands (colony false) t ∧ Dissolved t ∧ Fluid t ∧
      Deathless t ∧ Failure t := by
  refine ⟨outcome (colony false) islands,
    run_iff.mpr ⟨scenario_ready, colony_initial false, rfl⟩, fun _ => rfl, fun _ => rfl,
    (deathless_iff _).mpr (fun _ => ⟨Nat.succ_pos _, rfl⟩), ?_⟩
  intro one
  have path := one.2.2 left right
  cases path with
  | cons e _ => exact Or.elim e.2.2 id id

def exhausted : Plan Site := { chain true with stock := index }

theorem connectivity_insufficient :
    ∃ t, Run readyScenario exhausted (colony false) t ∧
      (∀ x y, Path (Bond t) x y) ∧ Failure t := by
  refine ⟨outcome (colony false) exhausted,
    run_iff.mpr ⟨scenario_ready, colony_initial false, rfl⟩, ?_,
    fun h => Nat.lt_irrefl 0 (h.2.1 left)⟩
  exact fun a b => ((routing true).connected a b).map
    fun _ _ e => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, e⟩

theorem collective_with_distress :
    SingleForm (result true) ∧ Collective (result true) ∧
    (result true).plan.lonely left ∧ (result true).plan.alienated right :=
  ⟨chain_single true, fun _ _ => True.intro, rfl, rfl⟩

/-- Change only the two independent report functions. -/
theorem calm_counterpart :
    ∃ t, Run readyScenario
      { chain true with lonely := fun _ => False, alienated := fun _ => False }
      (colony false) t ∧ SingleForm t ∧
      Collective t ∧ ∀ a, ¬ t.plan.lonely a ∧ ¬ t.plan.alienated a := by
  let p := { chain true with lonely := fun _ => False, alienated := fun _ => False }
  refine ⟨outcome (colony false) p, run_iff.mpr ⟨scenario_ready, colony_initial false, rfl⟩,
    ?_, fun _ _ => True.intro, fun _ => ⟨id, id⟩⟩
  exact (outcome_criterion (colony_initial false)).mpr
    ⟨fun _ => Nat.succ_pos _, (routing true).connected⟩

theorem single_without_collective :
    ∃ p t, Run readyScenario p (colony false) t ∧ SingleForm t ∧ ¬ Collective t := by
  let p := { chain true with access := fun a b => b = a }
  refine ⟨p, outcome (colony false) p,
    run_iff.mpr ⟨scenario_ready, colony_initial false, rfl⟩, ?_, fun h => ?_⟩
  · exact (outcome_criterion (colony_initial false)).mpr
      ⟨fun _ => Nat.succ_pos _, (routing true).connected⟩
  · have e : right = left := h left right
    cases e

theorem selective_return :
    ∃ u, Individual u left ∧ u.form right = .lcl ∧
      Alive u left 0 ∧ Collective u ∧ ¬ SingleForm u := by
  let choose : Site → Bool := fun a => match a with
    | left => true
    | _ => false
  obtain ⟨ind, live, _, _, split⟩ :=
    individual_existence_can_be_restored (chain_run true) (chain_single true) choose left rfl
  exact ⟨_, ind, rfl, live, fun _ _ => True.intro, split⟩

/-- Assembly overwrites the old maintenance policy even on valid inputs. -/
theorem no_uniform_inverse :
    ¬ ∃ undo : State Site → State Site, ∀ s, Initial s → undo (outcome s (chain true)) = s := by
  rintro ⟨undo, back⟩
  have eq : colony false = colony true :=
    (back _ (colony_initial false)).symm.trans (back _ (colony_initial true))
  exact Bool.noConfusion (congrArg (fun s => s.plan.renew left) eq)

end HIP.Examples

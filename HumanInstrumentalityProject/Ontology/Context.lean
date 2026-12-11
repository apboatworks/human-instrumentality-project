/-!
Pamphlet context (R01–R03, I02). This model selects SEELE's revised route.
The classification of fruit sources does not assert any donor is still alive.
-/
namespace HIP

/-- The glossary calls humanity the eighteenth Angel. The other nonhuman
Angels besides Adam are grouped together for the fruit distinction. -/
inductive Angel where
  | adam | other | humanity

inductive Fruit where
  | life | wisdom

def endowment : Angel → Fruit
  | .adam | .other => .life
  | .humanity => .wisdom

inductive Medium where
  | lilith | eva01

/-- Loss in the glossary and return in the episode notes occur at different times.
The two sources classify contributions, without specifying their acquisition. -/
structure Scenario where
  lastOpponentGone : Bool
  lostAtPlanning : Bool
  evaAvailable : Bool
  returnedAtOnset : Bool
  firstSource : Angel
  secondSource : Angel

/-- The planning decision is retained at onset. The Lilith branch records
the original intention only, without asserting feasibility. -/
def selectedMedium (s : Scenario) : Option Medium :=
  if s.lostAtPlanning then
    if s.evaAvailable then some .eva01 else none
  else some .lilith

def Ready (s : Scenario) : Prop :=
  s.lastOpponentGone = true ∧ s.lostAtPlanning = true ∧
  s.evaAvailable = true ∧ s.returnedAtOnset = true ∧
  endowment s.firstSource ≠ endowment s.secondSource

/-- Episode 26′ emblem, identified here by the chosen medium and the
joint presence of both fruits. No inference to P03, P04 or P05. -/
def TreeOfLife (s : Scenario) : Prop :=
  selectedMedium s = some .eva01 ∧
    ∀ f : Fruit, f = endowment s.firstSource ∨ f = endowment s.secondSource

def readyScenario : Scenario where
  lastOpponentGone := true
  lostAtPlanning := true
  evaAvailable := true
  returnedAtOnset := true
  firstSource := .humanity
  secondSource := .other

theorem scenario_ready : Ready readyScenario :=
  ⟨rfl, rfl, rfl, rfl, by intro h; cases h⟩

theorem ready_selects_eva01 {s : Scenario} (h : Ready s) :
    selectedMedium s = some .eva01 := by
  obtain ⟨_, lost, available, _⟩ := h
  unfold selectedMedium
  rw [lost, available]
  rfl

theorem ready_yields_tree {s : Scenario} (h : Ready s) : TreeOfLife s := by
  refine ⟨ready_selects_eva01 h, ?_⟩
  obtain ⟨_, _, _, _, distinct⟩ := h
  generalize endowment s.firstSource = a, endowment s.secondSource = b at distinct ⊢
  cases a <;> cases b <;> try exact (distinct rfl).elim
  all_goals intro f; cases f <;> first | exact Or.inl rfl | exact Or.inr rfl

end HIP

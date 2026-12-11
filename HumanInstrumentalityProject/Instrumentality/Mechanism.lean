import HumanInstrumentalityProject.Ontology.Context
import HumanInstrumentalityProject.Ontology.Humanity

namespace HIP

variable {H : Type}

/-- I03. The operation name is interpretive. It does not create any seams. -/
def antiAT (s : State H) : State H := { s with field := fun _ => false }

/-- No candidate seams from the old organization survive reduction (I02). -/
def gaf (s : State H) : State H :=
  { s with form := fun _ => .lcl, plan := { s.plan with seam := fun _ _ => False } }

def integrate (s : State H) (p : Plan H) : State H := { s with plan := p }

def outcome (s : State H) (p : Plan H) := integrate (gaf (antiAT s)) p

inductive Phase where
  | colony | impact | sea | assessed

/-- The revised route only. An assessed state may be a failure. -/
inductive Step (c : Scenario) (p : Plan H) : Phase → State H → Phase → State H → Prop
  | initiate {s} : Ready c → Initial s → Step c p .colony s .impact (antiAT s)
  | openGaf {s} : Step c p .impact s .sea (gaf s)
  | assemble {s} : Step c p .sea s .assessed (integrate s p)

def Run (c : Scenario) (p : Plan H) (s t : State H) :=
  ∃ a b, Step c p .colony s .impact a ∧ Step c p .impact a .sea b ∧
    Step c p .sea b .assessed t

def Failure (t : State H) := ¬ SingleForm t

theorem step_preserves_traces {c : Scenario} {p : Plan H} {i j} {s t : State H}
    (h : Step c p i s j t) : Preserved s t := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem anti_at_field_dissolves_boundaries (s : State H) :
    Dissolved (antiAT s) := fun _ => rfl

theorem run_iff {c : Scenario} {p : Plan H} {s t : State H} :
    Run c p s t ↔ Ready c ∧ Initial s ∧ t = outcome s p := by
  constructor
  · rintro ⟨a, b, h, k, l⟩
    cases h with
    | initiate hc hs =>
      cases k
      cases l
      exact ⟨hc, hs, rfl⟩
  · rintro ⟨hc, hs, rfl⟩
    exact ⟨_, _, .initiate hc hs, .openGaf, .assemble⟩

/-- I09. An additional option after assessment. Other sites retain their
forms and fields. This function does not restore the old access relation. -/
def restore (s : State H) (choose : H → Bool) : State H :=
  { s with
    field := fun x => choose x || s.field x
    form := fun x => if choose x then .body else s.form x }

end HIP

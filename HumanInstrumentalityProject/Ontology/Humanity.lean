namespace HIP

/-- Origins remain available for audit even when no separate person remains (I01). -/
def Plural (H : Type) := Nonempty H ∧ ∀ x : H, ∃ y : H, x ≠ y

structure Soul where
  label : Nat

inductive Form where
  | body
  | lcl

/-- Data supplied by an integration attempt. A seam is a candidate for
obligate fusion, not mere proximity or communication (I04, I06, I08). -/
structure Plan (H : Type) where
  seam : H → H → Prop
  stock : H → Nat
  renew : H → Bool
  access : H → H → Prop
  lonely : H → Prop
  alienated : H → Prop

structure State (H : Type) where
  soul : H → Soul
  memory : H → Nat
  field : H → Bool
  form : H → Form
  plan : Plan H

variable {H : Type} (s : State H)

def OpenAt (x : H) := s.field x = false ∧ s.form x = .lcl

def Dissolved := ∀ x, s.field x = false

def Fluid := ∀ x, s.form x = .lcl

def Bond (x y : H) :=
  OpenAt s x ∧ OpenAt s y ∧ (s.plan.seam x y ∨ s.plan.seam y x)

/-- Finite paths. An isolated site is its own component. -/
inductive Path (R : H → H → Prop) : H → H → Prop
  | nil (x) : Path R x x
  | cons {x y z} : R x y → Path R y z → Path R x z

def Separated (x y : H) := ¬ Path (Bond s) x y

def Individual (x : H) :=
  s.form x = .body ∧ ∀ y, x ≠ y → Separated s x y

/-- Individual and collective access refer only to the retained memory labels. -/
def Private (x : H) := ∀ y, s.plan.access x y ↔ y = x

def Collective := ∀ x y, s.plan.access x y

/-- I06. One unit consumed per tick, with at most one replacement unit. -/
def fuel (p : Plan H) (x : H) : Nat → Nat
  | 0 => p.stock x
  | n + 1 => (fuel p x n + (p.renew x).toNat) - 1

def Alive (x : H) (n : Nat) := 0 < fuel s.plan x n

def Mortal (x : H) := ∃ n, fuel s.plan x n = 0

def Deathless := ∀ x n, Alive s x n

def PersonalSurvival := ∀ x, Individual s x ∧ ∀ n, Alive s x n

/-- R07. Exactly one occupied living component covers all initial origins.
No field setting, particular medium, common mind or future lifespan is required here. -/
def SingleForm :=
  Nonempty H ∧ (∀ x, Alive s x 0) ∧ ∀ x y, Path (Bond s) x y

def Initial := Plural H ∧ ∀ x, s.field x = true ∧ s.form x = .body ∧
  Alive s x 0 ∧ Private s x

def Preserved (t : State H) := t.soul = s.soul ∧ t.memory = s.memory

end HIP

/-!
Noncanonical, deterministic zero-error communication. No input distribution.
A receiver gets one observation per sender per clock tick. An absent
observation differs from every delivered symbol. This file has no imports.
-/
namespace Exchange

structure Channel (H A : Type) where
  delay : H → H → Nat
  read : H → H → (Nat → A) → Nat → Option A

variable {H A I : Type} (c : Channel H A)

/-- Receiver first, sender second. Fidelity is quantified over all streams. -/
def Lossless := ∀ i j f n, c.read i j f (n + c.delay i j) = some (f n)

def Immediate := ∀ i j, c.delay i j = 0

def Perfect := Lossless c ∧ Immediate c

def Understands (i j : H) := ∀ f n, c.read i j f n = some (f n)

def Hidden (i j : H) :=
  ∃ (f g : Nat → A) (n : Nat), f n ≠ g n ∧ c.read i j f n = c.read i j g n

theorem perfect_understanding (h : Perfect c) (i j : H) : Understands c i j := by
  intro f n
  have k := h.1 i j f n
  rw [h.2 i j] at k
  exact k

theorem no_hidden_difference (h : Understands c i j) : ¬ Hidden c i j := by
  rintro ⟨f, g, n, diff, same⟩
  rw [h f n, h g n] at same
  exact diff (Option.some.inj same)

/-- No two distinct input streams can induce pointwise equal output
streams on a lossless link, even if transmission takes time. -/
theorem lossless_recovers (h : Lossless c) (i j : H) (f g : Nat → A)
    (same : ∀ t, c.read i j f t = c.read i j g t) : ∀ t, f t = g t := by
  intro t
  have e := same (t + c.delay i j)
  rw [h i j f t, h i j g t] at e
  exact Option.some.inj e

/-- A finite, public query sequence selects sender/time pairs. -/
def transcript (world : H → Nat → A) (i : H) (qs : List (H × Nat)) :=
  qs.map fun q => c.read i q.1 (world q.1) q.2

theorem common_transcript (h : Perfect c) (w : H → Nat → A)
    (i j : H) (qs : List (H × Nat)) :
    transcript c w i qs = transcript c w j qs := by
  unfold transcript
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.map_cons, ih, perfect_understanding c h i q.1,
      perfect_understanding c h j q.1]

/-- Identity assigned by the same transcript-only rule, without a private key. -/
theorem transcript_identity_collapse (h : Perfect c) (w : H → Nat → A)
    (qs : List (H × Nat)) (classify : List (Option A) → I)
    (identity : H → I) (rule : ∀ i, identity i = classify (transcript c w i qs))
    (i j : H) : identity i = identity j := by
  rw [rule i, rule j, common_transcript c h w i j qs]

def broadcast : Channel Bool Bool where
  delay _ _ := 0
  read _ _ f n := some (f n)

def signals (j : Bool) (_ : Nat) := j

/-- The first coordinate of an agent's state is its persistent origin. -/
def agent (i : Bool) (qs : List (Bool × Nat)) :=
  (i, transcript broadcast signals i qs)

theorem perfect_with_distinct_agents (qs : List (Bool × Nat)) :
    Perfect broadcast ∧ (agent false qs).2 = (agent true qs).2 ∧
      agent false qs ≠ agent true qs := by
  have h : Perfect broadcast := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨h, common_transcript broadcast h signals false true qs,
    fun e => Bool.noConfusion (congrArg Prod.fst e)⟩

def buffered : Channel Bool Bool where
  delay _ _ := 1
  read _ _ f
    | 0 => none
    | n + 1 => some (f n)

theorem latency_can_hide_current_input :
    Lossless buffered ∧ Hidden buffered false true :=
  ⟨fun _ _ _ _ => rfl, fun _ => false, fun _ => true, 0, by decide, rfl⟩

end Exchange

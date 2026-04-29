-- We use a namespace to keep things organized, similar to Agda's module
namespace Aristotle

axiom Term : Type

inductive Quantity where
  | universal
  | particular

inductive Quality where
  | affirmative
  | negative

structure CategoricalProposition where
  quantity : Quantity
  quality  : Quality
  subject  : Term
  predicate : Term -- 'object' in your Agda code

-- 3. The Turnstile (⊢) Notation
-- We postulate a 'Proof' property for propositions
axiom Proof : CategoricalProposition → Prop

-- Define the notation for the turnstile
notation "⊢ " p => Proof p

-- 4. Defining the A, I, E, O propositions
-- Standard Scholastic names: A (All), E (No), I (Some), O (Some...not)
def All_are (s p : Term) : CategoricalProposition :=
  ⟨.universal, .affirmative, s, p⟩

def No_are (s p : Term) : CategoricalProposition :=
  ⟨.universal, .negative, s, p⟩

def Some_are (s p : Term) : CategoricalProposition :=
  ⟨.particular, .affirmative, s, p⟩

def Some_arent (s p : Term) : CategoricalProposition :=
  ⟨.particular, .negative, s, p⟩

axiom neg : Term → Term
axiom dneg : ∀ (P : Term), neg (neg P) = P

def convert : CategoricalProposition → CategoricalProposition
  | ⟨quant, qual, s, p⟩ => ⟨quant, qual, p, s⟩

noncomputable def contrapose : CategoricalProposition → CategoricalProposition
  | ⟨quant, qual, s, p⟩ => ⟨quant, qual, neg s, neg p⟩

def complement : Quality → Quality
  | .affirmative => .negative
  | .negative    => .affirmative

noncomputable def obvert : CategoricalProposition → CategoricalProposition
  | ⟨quant, qual, s, p⟩ => ⟨quant, complement qual, s, neg p⟩

axiom Barbara {S M P : Term} :
  ⊢ (All_are M P) → ⊢ (All_are S M) → ⊢ (All_are S P)

-- 7. Example Application
axiom egoists : Term
axiom philosophers : Term
axiom cynics : Term

theorem All_cynics_are_philosophers :
  ⊢ (All_are egoists philosophers) →
  ⊢ (All_are cynics egoists) →
  ⊢ (All_are cynics philosophers) := by
  intro h1 h2
  apply Barbara h1 h2

end Aristotle

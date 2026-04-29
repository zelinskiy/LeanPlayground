namespace Syllogism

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
  predicate : Term

axiom Proof : CategoricalProposition → Prop
notation "⊢" p => Proof p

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

-- Figure 1: The "Perfect" Moods
axiom Barbara {S M P : Term}   : (⊢ All_are M P) → (⊢ All_are S M) → (⊢ All_are S P)
axiom Celarent {S M P : Term}  : (⊢ No_are M P)  → (⊢ All_are S M) → (⊢ No_are S P)
axiom Darii {S M P : Term}     : (⊢ All_are M P) → (⊢ Some_are S M) → (⊢ Some_are S P)
axiom Ferio {S M P : Term}     : (⊢ No_are M P)  → (⊢ Some_are S M) → (⊢ Some_arent S P)

-- Figure 2: Middle Term is Predicate
axiom Cesare {S M P : Term}    : (⊢ No_are P M)  → (⊢ All_are S M) → (⊢ No_are S P)
axiom Camestres {S M P : Term} : (⊢ All_are P M) → (⊢ No_are S M)  → (⊢ No_are S P)
axiom Festino {S M P : Term}   : (⊢ No_are P M)  → (⊢ Some_are S M) → (⊢ Some_arent S P)
axiom Baroco {S M P : Term}    : (⊢ All_are P M) → (⊢ Some_arent S M) → (⊢ Some_arent S P)

-- Figure 3: Middle Term is Subject
axiom Darapti {S M P : Term}   : (⊢ All_are M P) → (⊢ All_are M S) → (⊢ Some_are S P)
axiom Disamis {S M P : Term}   : (⊢ Some_are M P) → (⊢ All_are M S) → (⊢ Some_are S P)
axiom Datisi {S M P : Term}    : (⊢ All_are M P) → (⊢ Some_are M S) → (⊢ Some_are S P)
axiom Felapton {S M P : Term}  : (⊢ No_are M P)  → (⊢ All_are M S) → (⊢ Some_arent S P)
axiom Bocardo {S M P : Term}   : (⊢ Some_arent M P) → (⊢ All_are M S) → (⊢ Some_arent S P)
axiom Ferison {S M P : Term}   : (⊢ No_are M P)  → (⊢ Some_are M S) → (⊢ Some_arent S P)

-- Figure 4: Reverse arrangement
axiom Bramantip {S M P : Term} : (⊢ All_are P M) → (⊢ All_are M S) → (⊢ Some_are S P)
axiom Camenes {S M P : Term}   : (⊢ All_are P M) → (⊢ No_are M S)  → (⊢ No_are S P)
axiom Dimaris {S M P : Term}   : (⊢ Some_are P M) → (⊢ All_are M S) → (⊢ Some_are S P)
axiom Fesapo {S M P : Term}    : (⊢ No_are P M)  → (⊢ All_are M S) → (⊢ Some_arent S P)
axiom Fresison {S M P : Term}  : (⊢ No_are P M)  → (⊢ Some_are M S) → (⊢ Some_arent S P)

-- Example
axiom egoists : Term
axiom philosophers : Term
axiom cynics : Term

theorem All_cynics_are_philosophers :
  (⊢ All_are egoists philosophers) →
  (⊢ All_are cynics egoists) →
  (⊢ All_are cynics philosophers) := by
  intro h1 h2
  apply Barbara h1 h2

end Syllogism

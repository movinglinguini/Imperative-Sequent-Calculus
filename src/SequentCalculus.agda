{-
  Imperative Programs? With Agda and Sequent Calculus

  Demonstrates an idea for representing imperative-ish programs using
  a basic sequent calculus.
-}

open import Data.List
open import Data.List.Membership.Propositional
open import Data.List.Relation.Unary.Any
open import Relation.Binary.PropositionalEquality
open import Data.String

module SequentCalculus where

  -- We're going to work with two basic propositions: atoms
  -- and implications.
  infix 5 _⊃_
  data Prop : Set where
    atom : String -> Prop
    _⊃_  : Prop -> Prop -> Prop


  -- Expression Language
  data Expr : Set where
    -- We got variables and constant expressions
    var : String → Expr
    const : String → Expr
    -- We have a lambda abstraction and its counterpart,
    -- a let-binding with an embedded function application.
    ƛ_⇒_ : String → Expr → Expr
    letapp_←_⟨_⟩⇒_ : String → String → Expr → Expr → Expr
    -- We have a regular letbinding
    letbind_←_⇒_ : String → Expr → Expr → Expr
    -- We have a let-binding for an axiom
    letax_be_⨾_ : String → String → Expr → Expr

  -- We have two different kinds of judgments.
  -- An axiom judgment pairs a constant expression with an atomic proposition.
  -- A regular judgment pairs a variable name with a proposition.
  data AxiomJudgment : Set where
    _÷_ : (c : Expr) → (p : Prop) → AxiomJudgment
  
  data Judgment : Set where
    _⦂_ : (x : Expr) → (p : Prop) → Judgment

  -- An axiom context is just a list of axiom judgments.
  AxiomContext = List AxiomJudgment
  -- A regular context is a list of regular judgments.
  Context = List Judgment

  variable
    A B C : Prop
    x y z : String
    c d e : String
    E1 E2 E3 : Expr
    Γ : List Judgment
    Δ : List AxiomJudgment

  -- Now for our typing rules.
  -- We'll use Γ for our regular context, and Δ for our axiom context.
  data _⨾_⇒_ : AxiomContext → Context → Judgment → Set where
    -- The id rule says that if we have a variable x with proposition p
    -- in our context, then we can conclude x ⦂ p.
    id : ((var x) ⦂ A ∈ Γ) 
      → Δ ⨾ Γ ⇒ ((var x) ⦂ A)
    
    -- The axiom rule says that if we have a constant c with proposition p
    -- in our axiom context, then we can conclude c ⦂ p.
    axiom : ∀ {Γ Δ c p} → ((const c) ÷ (atom p) ∈ Δ) 
      → Δ ⨾ Γ ⇒ ((const c) ⦂ (atom p))

    -- Implication right is just the implication introduction
    -- we know and love.
    ⊃-R : ∀ {Γ Δ x A B E} 
      → (Δ ⨾ ((var x) ⦂ A) ∷ Γ ⇒ (E ⦂ B))
      → Δ ⨾ Γ ⇒ ((ƛ x ⇒ E) ⦂ (A ⊃ B))
    
    -- Implication left is a bit more complex.
    -- I think of it as saying that if we have a function in our context,
    -- we can apply it by providing an argument of the appropriate type,
    -- and then continue with its result.
    ⊃-L : ∀ {Γ Δ x y A B C E1 E2}
      → ((var x) ⦂ (A ⊃ B)) ∈ Γ
      → Δ ⨾ Γ ⇒ (E1 ⦂ A) → Δ ⨾ (((var y) ⦂ B) ∷ Γ) ⇒ (E2 ⦂ C)
      ---------------------------------------------------------- 
      → Δ ⨾ Γ ⇒ ((letapp y ← x ⟨ E1 ⟩⇒ E2) ⦂ C)

    -- The let-binding rule is straightforward.
    letbind : ∀ {Γ Δ x A B E1 E2}
      → Δ ⨾ Γ ⇒ (E1 ⦂ A)  →   Δ ⨾ ((var x) ⦂ A) ∷ Γ ⇒ (E2 ⦂ B)
      ------------------------------------------
      → Δ ⨾ Γ ⇒ ((letbind x ← E1 ⇒ E2) ⦂ B)

    -- The let-axiom rule allows us to introduce a new axiom
    -- into our axiom context.
    letax : ∀ {Γ Δ c p E}
      → ((const c) ÷ (atom p) ∷ Δ) ⨾ Γ ⇒ (E ⦂ A)
      ------------------------------------------
      → Δ ⨾ Γ ⇒ ((letax c be p ⨾ E) ⦂ A)

  -- Example: Type checking a simple program.
  -- This program introduces three axioms: "1", "L3", and "PhD".
  -- It then defines two functions: one that always returns "L3",
  -- and another that always returns "PhD".
  -- It applies the first function to "1", binds the result to y,
  -- then applies the second function to y, and binds the result to w.
  -- Finally, it returns w, which should have the type "PhD".
  example : [] ⨾ [] ⇒ ((
    letax "1" be "1" ⨾ (
    letax "L3" be "L3" ⨾ (
    letax "PhD" be "PhD" ⨾ (
    letbind "x" ← (ƛ "h" ⇒ (const "L3")) ⇒ (
    letbind "z" ← (ƛ "i" ⇒ (const "PhD")) ⇒ (
    letapp "y" ← "x" ⟨ (const "1") ⟩⇒ (
    letapp "w" ← "z" ⟨ (var "y") ⟩⇒ 
      (var "w")
    ))))))) ⦂ (atom "PhD"))
  example = 
    letax (
      letax (
        letax (
          letbind 
            (⊃-R (axiom (there (here refl)))) 
            (letbind 
              (⊃-R (axiom (here refl))) 
              (⊃-L (there (here refl)) 
                (axiom (there (there (here refl)))) 
                (⊃-L (there (here refl)) 
                  (id (here refl)) 
                  (id (here refl))))))))
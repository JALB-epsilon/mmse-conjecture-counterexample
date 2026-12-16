import USetup

/-! # Complex profiles for positive finite clouds -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal
namespace MMSE

namespace Inverse

/-- Closed angular sector at complex signal level `s`. -/
structure Sector (A : ℝ) (s : ℂ) : Prop where
  large : 16 ≤ A
  pos : 0 < s.re
  angle : |s.im| ≤ π / (A + 10 * Real.log A) * s.re

/-- Unnormalized physical Gaussian kernel. -/
def ek (s : ℂ) (y u : ℝ) : ℂ :=
  Complex.exp (-(s * ((y : ℂ) - u)^2 / 2))

def gk (S y u : ℝ) : ℝ := Real.exp (-(S * (y-u)^2 / 2))

def prefactor (s : ℂ) : ℂ := s * s ^ (1/2 : ℂ) / (√(2*π) : ℝ)

namespace Cloud

/-- Mass and minimum site weight for the uniform strip estimates. -/
structure Controlled (P : Cloud) (A : ℝ) : Prop where
  total_le : P.total ≤ 2
  floor : ∀ u ∈ P.S, Real.exp (-A) ≤ P.w u

def D (P : Cloud) (s : ℂ) (y : ℝ) : ℂ := ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u

def Dpos (P : Cloud) (S y : ℝ) : ℝ := ∑ u ∈ P.S, P.w u * gk S y u

def N (P : Cloud) (s : ℂ) (y : ℝ) : ℂ := ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * u

def m (P : Cloud) (s : ℂ) (y : ℝ) : ℂ := P.N s y / P.D s y

def R (P : Cloud) (s : ℂ) (y : ℝ) : ℂ :=
  ∑ u ∈ P.S, (P.w u : ℂ) * ek s y u * ((u : ℂ) - P.m s y)^2

/-- Complex profile in the signal variable. At real `s > 0` this is `s * P.value s`. -/
def B (P : Cloud) (s : ℂ) : ℂ := prefactor s * ∫ y : ℝ, P.R s y

/-- Equality of the full cloud with the sum of a finite family of subclouds. -/
def Groups {ι : Type*} (P : Cloud) (I : Finset ι) (H : ι → Cloud) : Prop :=
  ∀ u, P.w u = ∑ i ∈ I, (H i).w u

def Spaced (P : Cloud) (d : ℝ) : Prop :=
  ∀ u ∈ P.S, ∀ v ∈ P.S, u ≠ v → d ≤ |u-v|

def Nearest (P : Cloud) (y u : ℝ) : Prop := u ∈ P.S ∧ ∀ v ∈ P.S, |y-u| ≤ |y-v|

end Cloud

end Inverse

end MMSE

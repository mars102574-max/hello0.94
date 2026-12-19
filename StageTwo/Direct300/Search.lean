import Direct300.Kernel.Compile
import Direct300.Kernel.Result

/-! Public interface for the in-Lean search and checker. An explicit page
query returns candidates only. Compiling a window requires the sign proofs,
both Turing bounds, and agreement with the declared schedule. -/
namespace Direct300
set_option autoImplicit false

def Slice.searchPage (s : Slice) (i : Nat) (rate : Nat := 64) : Option (List Kernel.Bracket) :=
  if i < s.pages && 0 < rate && Kernel.unit % rate == 0 then
    some (Kernel.page s i rate)
  else none

end Direct300

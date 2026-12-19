import Direct300.Kernel.Compile
import Direct300.Kernel.Result

namespace Direct300
set_option autoImplicit false

def Slice.searchPage (s : Slice) (i : Nat) : Option (List Kernel.Bracket) :=
  Kernel.page s i

end Direct300

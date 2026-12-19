import Joins.G30
import Direct300.Search

namespace Direct300.S2942
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10625398595 10628841979 34242158712 34253803724

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2942

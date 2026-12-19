import Joins.G77
import Direct300.Search

namespace Direct300.S7660
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26478622970 26481924197 89179826781 89191470731

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7660

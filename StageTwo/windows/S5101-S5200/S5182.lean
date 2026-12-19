import Joins.G52
import Direct300.Search

namespace Direct300.S5182
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18233057301 18236415052 60326120154 60337764103

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5182

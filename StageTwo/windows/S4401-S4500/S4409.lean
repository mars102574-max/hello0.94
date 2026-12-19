import Joins.G45
import Direct300.Search

namespace Direct300.S4409
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15628528654 15631910325 51325347265 51336991213

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4409

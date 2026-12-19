import Joins.G52
import Direct300.Search

namespace Direct300.S5117
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18014742322 18018101930 59569263443 59580907392

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5117

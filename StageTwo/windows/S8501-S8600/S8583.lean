import Joins.G86
import Direct300.Search

namespace Direct300.S8583
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29518077326 29521362446 99927192084 99938836035

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8583

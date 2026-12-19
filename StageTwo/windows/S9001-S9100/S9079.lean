import Joins.G91
import Direct300.Search

namespace Direct300.S9079
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31145522454 31148799677 105702590988 105714234936

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9079

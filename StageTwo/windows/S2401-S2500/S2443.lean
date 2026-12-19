import Joins.G25
import Direct300.Search

namespace Direct300.S2443
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8900156789 8903629120 28431299009 28442944018

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2443

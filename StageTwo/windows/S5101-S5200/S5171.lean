import Joins.G52
import Direct300.Search

namespace Direct300.S5171
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18196120163 18199478227 60198036711 60209680661

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5171

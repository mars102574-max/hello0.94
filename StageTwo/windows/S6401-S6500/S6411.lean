import Joins.G65
import Direct300.Search

namespace Direct300.S6411
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22339958451 22343285189 74636533975 74648177925

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6411

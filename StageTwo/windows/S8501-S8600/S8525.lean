import Joins.G86
import Direct300.Search

namespace Direct300.S8525
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29327512209 29330798284 99251843019 99263486967

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8525

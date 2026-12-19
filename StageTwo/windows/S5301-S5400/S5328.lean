import Joins.G54
import Direct300.Search

namespace Direct300.S5328
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18722991619 18726345289 62026136767 62037780716

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5328

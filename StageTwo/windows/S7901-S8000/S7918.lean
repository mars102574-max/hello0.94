import Joins.G80
import Direct300.Search

namespace Direct300.S7918
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27329731175 27333027696 92183965729 92195609677

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7918

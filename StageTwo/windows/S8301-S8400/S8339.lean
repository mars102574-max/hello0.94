import Joins.G84
import Direct300.Search

namespace Direct300.S8339
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28716012251 28719301440 97086068428 97097712379

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8339

import Joins.G67
import Direct300.Search

namespace Direct300.S6620
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23034762770 23038084882 77070119401 77081763351

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6620

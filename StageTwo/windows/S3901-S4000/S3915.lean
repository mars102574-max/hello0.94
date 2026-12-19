import Joins.G40
import Direct300.Search

namespace Direct300.S3915
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13953528594 13956928386 45572752887 45584397896

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3915

import Joins.G36
import Direct300.Search

namespace Direct300.S3550
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 12709942377 12713356978 41322324446 41333969456

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3550

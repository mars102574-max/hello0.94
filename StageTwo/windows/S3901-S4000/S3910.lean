import Joins.G40
import Direct300.Search

namespace Direct300.S3910
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13936529056 13939929041 45514527840 45526172851

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3910

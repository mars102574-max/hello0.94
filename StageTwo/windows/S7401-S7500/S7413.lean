import Direct300.Schedule

namespace Direct300.S7413

def slice : Slice := ⟨25662644411, 25665950307, 86303771280, 86315415230, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206619 := by decide +kernel

def plan : Schedule 25662644411 25665950307 86303771280 86315415230 :=
  .leaf slice bounds.1

end Direct300.S7413

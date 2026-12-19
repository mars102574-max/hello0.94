import Direct300.Schedule

namespace Direct300.S0500

def slice : Slice := ⟨1968011355, 1971747207, 5814095316, 5825727286, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233491 := by decide +kernel

def plan : Schedule 1968011355 1971747207 5814095316 5825727286 :=
  .leaf slice bounds.1

end Direct300.S0500

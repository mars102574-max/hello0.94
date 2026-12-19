import Direct300.Schedule

namespace Direct300.S6927

def slice : Slice := ⟨24053645966, 24056961562, 80644811868, 80656455818, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207225 := by decide +kernel

def plan : Schedule 24053645966 24056961562 80644811868 80656455818 :=
  .leaf slice bounds.1

end Direct300.S6927

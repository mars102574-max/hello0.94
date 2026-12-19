import Direct300.Schedule

namespace Direct300.S6926

def slice : Slice := ⟨24050330349, 24053645966, 80633167917, 80644811868, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207227 := by decide +kernel

def plan : Schedule 24050330349 24053645966 80633167917 80644811868 :=
  .leaf slice bounds.1

end Direct300.S6926

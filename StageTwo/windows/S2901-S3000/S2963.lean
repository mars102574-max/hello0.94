import Direct300.Schedule

namespace Direct300.S2963

def slice : Slice := ⟨10697698642, 10701140927, 34486703911, 34498348922, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215143 := by decide +kernel

def plan : Schedule 10697698642 10701140927 34486703911 34498348922 :=
  .leaf slice bounds.1

end Direct300.S2963

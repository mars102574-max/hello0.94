import Direct300.Schedule

namespace Direct300.S8102

def slice : Slice := ⟨27935991935, 27939285200, 94326452420, 94338096368, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205830 := by decide +kernel

def plan : Schedule 27935991935 27939285200 94326452420 94338096368 :=
  .leaf slice bounds.1

end Direct300.S8102

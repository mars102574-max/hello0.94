import Direct300.Schedule

namespace Direct300.S8996

def slice : Slice := ⟨30873458925, 30876737436, 104736143190, 104747787138, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204907 := by decide +kernel

def plan : Schedule 30873458925 30876737436 104736143190 104747787138 :=
  .leaf slice bounds.1

end Direct300.S8996

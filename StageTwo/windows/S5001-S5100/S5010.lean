import Direct300.Schedule

namespace Direct300.S5010

def slice : Slice := ⟨17655096720, 17658459443, 58323360856, 58335004808, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210171 := by decide +kernel

def plan : Schedule 17655096720 17658459443 58323360856 58335004808 :=
  .leaf slice bounds.1

end Direct300.S5010

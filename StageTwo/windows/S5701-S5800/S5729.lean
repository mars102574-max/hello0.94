import Direct300.Schedule

namespace Direct300.S5729

def slice : Slice := ⟨20065663019, 20069006077, 66695360481, 66707004430, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208942 := by decide +kernel

def plan : Schedule 20065663019 20069006077 66695360481 66707004430 :=
  .leaf slice bounds.1

end Direct300.S5729

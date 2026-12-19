import Direct300.Schedule

namespace Direct300.S5730

def slice : Slice := ⟨20069006077, 20072349109, 66707004430, 66718648378, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208940 := by decide +kernel

def plan : Schedule 20069006077 20072349109 66707004430 66718648378 :=
  .leaf slice bounds.1

end Direct300.S5730

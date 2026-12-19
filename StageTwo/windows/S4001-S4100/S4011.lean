import Direct300.Schedule

namespace Direct300.S4011

def slice : Slice := ⟨14279734673, 14283130818, 46690673794, 46702318800, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 212260 := by decide +kernel

def plan : Schedule 14279734673 14283130818 46690673794 46702318800 :=
  .leaf slice bounds.1

end Direct300.S4011

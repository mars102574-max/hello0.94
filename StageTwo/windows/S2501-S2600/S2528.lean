import Direct300.Schedule

namespace Direct300.S2528

def slice : Slice := ⟨9195078278, 9198545246, 29421124810, 29432769819, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216686 := by decide +kernel

def plan : Schedule 9195078278 9198545246 29421124810 29432769819 :=
  .leaf slice bounds.1

end Direct300.S2528

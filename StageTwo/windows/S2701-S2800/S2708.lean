import Direct300.Schedule

namespace Direct300.S2708

def slice : Slice := ⟨9818159699, 9821615932, 31517226506, 31528871516, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216015 := by decide +kernel

def plan : Schedule 9818159699 9821615932 31517226506 31528871516 :=
  .leaf slice bounds.1

end Direct300.S2708

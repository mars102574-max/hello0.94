import Direct300.Schedule

namespace Direct300.S5305

def slice : Slice := ⟨18645849590, 18649203895, 61758325932, 61769969882, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209645 := by decide +kernel

def plan : Schedule 18645849590 18649203895 61758325932 61769969882 :=
  .leaf slice bounds.1

end Direct300.S5305

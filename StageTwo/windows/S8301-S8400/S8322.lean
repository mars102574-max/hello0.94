import Direct300.Schedule

namespace Direct300.S8322

def slice : Slice := ⟨28660093455, 28663382932, 96888121289, 96899765239, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205593 := by decide +kernel

def plan : Schedule 28660093455 28663382932 96888121289 96899765239 :=
  .leaf slice bounds.1

end Direct300.S8322

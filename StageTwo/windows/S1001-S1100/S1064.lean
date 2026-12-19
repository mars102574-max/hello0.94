import Direct300.Schedule

namespace Direct300.S1064

def slice : Slice := ⟨4032783394, 4036387180, 12374526181, 12386158153, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225237 := by decide +kernel

def plan : Schedule 4032783394 4036387180 12374526181 12386158153 :=
  .leaf slice bounds.1

end Direct300.S1064

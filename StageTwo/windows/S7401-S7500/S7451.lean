import Direct300.Schedule

namespace Direct300.S7451

def slice : Slice := ⟨25788254947, 25791560114, 86746241355, 86757885306, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206573 := by decide +kernel

def plan : Schedule 25788254947 25791560114 86746241355 86757885306 :=
  .leaf slice bounds.1

end Direct300.S7451

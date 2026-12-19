import Direct300.Schedule

namespace Direct300.S8418

def slice : Slice := ⟨28975806129, 28979093986, 98005940431, 98017584380, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205492 := by decide +kernel

def plan : Schedule 28975806129 28979093986 98005940431 98017584380 :=
  .leaf slice bounds.1

end Direct300.S8418

import Direct300.Schedule

namespace Direct300.S1347

def slice : Slice := ⟨5047470799, 5051039151, 15668368676, 15680013683, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 223022 := by decide +kernel

def plan : Schedule 5047470799 5051039151 15668368676 15680013683 :=
  .leaf slice bounds.1

end Direct300.S1347

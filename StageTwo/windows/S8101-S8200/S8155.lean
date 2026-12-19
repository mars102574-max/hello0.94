import Direct300.Schedule

namespace Direct300.S8155

def slice : Slice := ⟨28110510985, 28113803328, 94943581738, 94955225688, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205772 := by decide +kernel

def plan : Schedule 28110510985 28113803328 94943581738 94955225688 :=
  .leaf slice bounds.1

end Direct300.S8155

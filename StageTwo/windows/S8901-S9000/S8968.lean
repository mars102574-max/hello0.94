import Direct300.Schedule

namespace Direct300.S8968

def slice : Slice := ⟨30781654265, 30784933214, 104410112605, 104421756555, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204935 := by decide +kernel

def plan : Schedule 30781654265 30784933214 104410112605 104421756555 :=
  .leaf slice bounds.1

end Direct300.S8968

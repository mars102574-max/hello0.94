import Direct300.Schedule

namespace Direct300.S1593

def slice : Slice := ⟨5921803997, 5925344772, 18533040995, 18544686003, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221299 := by decide +kernel

def plan : Schedule 5921803997 5925344772 18533040995 18544686003 :=
  .leaf slice bounds.1

end Direct300.S1593

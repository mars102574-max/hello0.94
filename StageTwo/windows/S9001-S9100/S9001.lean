import Direct300.Schedule

namespace Direct300.S9001

def slice : Slice := ⟨30889851325, 30893129759, 104794362934, 104806006885, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204903 := by decide +kernel

def plan : Schedule 30889851325 30893129759 104794362934 104806006885 :=
  .leaf slice bounds.1

end Direct300.S9001

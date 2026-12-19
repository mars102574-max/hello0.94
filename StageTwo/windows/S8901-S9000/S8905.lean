import Direct300.Schedule

namespace Direct300.S8905

def slice : Slice := ⟨30575048844, 30578328783, 103676543791, 103688187740, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204997 := by decide +kernel

def plan : Schedule 30575048844 30578328783 103676543791 103688187740 :=
  .leaf slice bounds.1

end Direct300.S8905

import Direct300.Schedule

namespace Direct300.S8906

def slice : Slice := ⟨30578328783, 30581608706, 103688187740, 103699831689, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204996 := by decide +kernel

def plan : Schedule 30578328783 30581608706 103688187740 103699831689 :=
  .leaf slice bounds.1

end Direct300.S8906

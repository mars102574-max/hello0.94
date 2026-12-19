import Direct300.Schedule

namespace Direct300.S8974

def slice : Slice := ⟨30801327724, 30804606579, 104479976302, 104491620251, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204929 := by decide +kernel

def plan : Schedule 30801327724 30804606579 104479976302 104491620251 :=
  .leaf slice bounds.1

end Direct300.S8974

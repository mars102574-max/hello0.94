import Direct300.Schedule

namespace Direct300.S4606

def slice : Slice := ⟨16294075332, 16297450498, 53619205299, 53630849248, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210948 := by decide +kernel

def plan : Schedule 16294075332 16297450498 53619205299 53630849248 :=
  .leaf slice bounds.1

end Direct300.S4606

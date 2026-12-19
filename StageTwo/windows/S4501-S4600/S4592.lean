import Direct300.Schedule

namespace Direct300.S4592

def slice : Slice := ⟨16246819616, 16250195235, 53456190004, 53467833955, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210977 := by decide +kernel

def plan : Schedule 16246819616 16250195235 53456190004 53467833955 :=
  .leaf slice bounds.1

end Direct300.S4592

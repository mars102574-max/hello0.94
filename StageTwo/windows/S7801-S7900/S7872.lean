import Direct300.Schedule

namespace Direct300.S7872

def slice : Slice := ⟨27178071796, 27181369144, 91648344057, 91659988007, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206085 := by decide +kernel

def plan : Schedule 27178071796 27181369144 91648344057 91659988007 :=
  .leaf slice bounds.1

end Direct300.S7872

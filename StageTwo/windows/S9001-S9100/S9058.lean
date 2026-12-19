import Direct300.Schedule

namespace Direct300.S9058

def slice : Slice := ⟨31076697201, 31079974749, 105458068050, 105469712001, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204847 := by decide +kernel

def plan : Schedule 31076697201 31079974749 105458068050 105469712001 :=
  .leaf slice bounds.1

end Direct300.S9058

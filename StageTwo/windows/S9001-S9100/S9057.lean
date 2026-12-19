import Direct300.Schedule

namespace Direct300.S9057

def slice : Slice := ⟨31073419638, 31076697201, 105446424101, 105458068050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204848 := by decide +kernel

def plan : Schedule 31073419638 31076697201 105446424101 105458068050 :=
  .leaf slice bounds.1

end Direct300.S9057

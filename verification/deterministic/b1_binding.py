"""One B1 controller for the public binding row."""
from b1_for import Controller

runner = Controller("binding")
project,sources = runner.project,runner.sources
bind,approved = runner.bind,runner.approved
produce,check = runner.produce,runner.check

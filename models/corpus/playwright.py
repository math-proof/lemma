# ps aux | grep run.py | grep -v grep | grep -v train
# pip install playwright
# playwright install-deps 
# playwright install
import sys, os, subprocess, regex as re
from colorama.ansi import Fore, Style
PATIENCE = 10
patience_cnt = 0
def handle_console(message, criteria):
    # Check the type of the message and print it
    print(f"console {message.type}: {message.text}")
    global patience_cnt
    if m := re.fullmatch(f"{criteria} = (\d+)", message.text):
        if m[1] == '0':
            patience_cnt += 1
            print(f"{Fore.RED}patience_cnt = {patience_cnt}{Style.RESET_ALL}")
            if patience_cnt >= PATIENCE:
                print(f"{Fore.RED}patience_cnt exceeds maximum PATIENCE = {PATIENCE}, exiting...{Style.RESET_ALL}")
                # Get the current process ID
                pid = os.getpid()
                # Kill the process
                subprocess.run(['kill', str(pid)])
                sys.exit(0)
        else:
            patience_cnt = 0

# bash run.sh models/corpus/playwright/sync_playwright --url "http://www.lemma.cn/lean/?module=Tensor.DotDot.eq.Dot_Dot#lean4web" &
def sync_playwright(url, criteria='rowcount', sql=None, patience=10):
    if sql:
        from urllib import parse
        sql = parse.quote(sql)
        url = f"{url}&sql={sql}"

    print('executing sync_playwright with url:')
    print(url)
    global PATIENCE
    PATIENCE = patience
    from playwright.sync_api import sync_playwright
    with sync_playwright() as p:
        browser = p.chromium.launch()
        page = browser.new_page()
        # Add the event listener for console messages
        page.on('console', lambda msg: handle_console(msg, criteria))

        page.goto(url)

        if page.title() == 'Login - Adminer':
            # Wait for the password input to be visible
            user_input = page.locator('select[name="auth[user]"]')
            user_input.wait_for()
            user_input.select_option(os.environ['MYSQL_USER'])

            password_input = page.locator('input[name="auth[password]"]')
            password_input.wait_for()
            password_input.fill(os.environ['MYSQL_PASSWORD'])

            login_button = page.locator('input[type="submit"]')
            # playwright._impl._errors.TimeoutError: Locator.click: Timeout 30000ms exceeded.
            login_button.click(timeout=3000000)

        page.wait_for_timeout(600000000)  # about for 1 weeks
        browser.close()
